package blockrecord

import (
	"errors"
	"fmt"
	"math/big"
	"strings"
)

// Window R18.1 fixes escaper 0, upper date 1 and probe precision 32.
// Early is a temporary excursion; Lower is a later return.
type Window struct {
	Launch               Launch
	Radius, Early, Lower *big.Rat
}

func (w Window) String() string {
	return fmt.Sprintf("TB1W R18.1 %s 0 %s %s 1 32 %s",
		w.Radius.RatString(), w.Early.RatString(), w.Lower.RatString(), w.Launch.String())
}

// ParseWindow checks the requested event and launch, not the physical claim.
func ParseWindow(launch, radius, record string) (Window, error) {
	var w Window
	if len(record) > 8192 {
		return w, ErrLimit
	}
	f := strings.SplitN(record, " ", 9)
	if len(f) != 9 || f[0] != "TB1W" || f[1] != "R18.1" || f[3] != "0" || f[6] != "1" || f[7] != "32" {
		return w, errors.New("unsupported window")
	}
	if f[8] != launch || f[2] != radius {
		return w, errors.New("event or launch mismatch")
	}
	var err error
	if w.Launch, err = ParseLaunch(launch); err != nil {
		return w, err
	}
	if w.Radius, err = fraction(radius); err != nil || w.Radius.Sign() <= 0 {
		return w, errors.New("invalid diameter threshold")
	}
	if w.Early, err = fraction(f[4]); err != nil {
		return w, err
	}
	if w.Lower, err = fraction(f[5]); err != nil {
		return w, err
	}
	if w.Early.Sign() <= 0 || w.Early.Cmp(w.Lower) >= 0 || w.Lower.Cmp(big.NewRat(1, 2)) < 0 || w.Lower.Cmp(big.NewRat(1, 1)) >= 0 {
		return w, errors.New("invalid return dates")
	}
	return w, nil
}
