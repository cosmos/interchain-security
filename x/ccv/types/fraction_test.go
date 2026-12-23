package types_test

import (
	"testing"

	"cosmossdk.io/math"
	"github.com/cosmos/interchain-security/v7/x/ccv/types"
	"github.com/stretchr/testify/require"
)

func TestValidateFractionNilNoPanic(t *testing.T) {
	require.NotPanics(t, func() {
		err := types.ValidateFraction(math.LegacyDec{})
		require.Error(t, err)
	})
}
