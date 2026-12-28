import OpenRecursionMath.MoveSupport
import OpenRecursionMath.MoveCheck0
import OpenRecursionMath.MoveCheck1
import OpenRecursionMath.MoveCheck2
import OpenRecursionMath.MoveCheck3
import OpenRecursionMath.MoveCheck4
import OpenRecursionMath.MoveCheck5
import OpenRecursionMath.MoveCheck6
import OpenRecursionMath.MoveCheck7
import OpenRecursionMath.MoveCheck8
import OpenRecursionMath.MoveCheck9
import OpenRecursionMath.MoveCheck10
import OpenRecursionMath.MoveCheck11
namespace OpenRecursion.Math.Move
theorem checked : LocalTest := by
  intro s hs x b hx imp
  by_cases h : s.val < 54
  · exact upgrade0 s (by omega) h hx imp
  by_cases h : s.val < 55
  · exact upgrade1 s (by omega) h hx imp
  by_cases h : s.val < 56
  · exact upgrade2 s (by omega) h hx imp
  by_cases h : s.val < 64
  · exact upgrade3 s (by omega) h hx imp
  by_cases h : s.val < 65
  · exact upgrade4 s (by omega) h hx imp
  by_cases h : s.val < 66
  · exact upgrade5 s (by omega) h hx imp
  by_cases h : s.val < 67
  · exact upgrade6 s (by omega) h hx imp
  by_cases h : s.val < 98
  · exact upgrade7 s (by omega) h hx imp
  by_cases h : s.val < 150
  · exact upgrade8 s (by omega) h hx imp
  by_cases h : s.val < 276
  · exact upgrade9 s (by omega) h hx imp
  by_cases h : s.val < 459
  · exact upgrade10 s (by omega) h hx imp
  by_cases h : s.val < 638
  · exact upgrade11 s (by omega) h hx imp
  omega
end OpenRecursion.Math.Move
