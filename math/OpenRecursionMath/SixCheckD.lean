import OpenRecursionMath.SixModel
namespace OpenRecursion.Math.Six
set_option maxHeartbeats 0

theorem upgrade0 {x b : X} (hx : Box rows x) (imp : ip b (point (seed 0)) < ip b x) :
    ∃ k, ip b (point (seed 0)) < ip b (point (dest k)) := by
  have certificate : trial 0 (include_str "SixData/cone00.txt") = true := by native_decide
  exact solve_spec certificate hx imp

theorem upgrade1 {x b : X} (hx : Box rows x) (imp : ip b (point (seed 1)) < ip b x) :
    ∃ k, ip b (point (seed 1)) < ip b (point (dest k)) := by
  have certificate : trial 1 (include_str "SixData/cone01.txt") = true := by native_decide
  exact solve_spec certificate hx imp

theorem upgrade3 {x b : X} (hx : Box rows x) (imp : ip b (point (seed 3)) < ip b x) :
    ∃ k, ip b (point (seed 3)) < ip b (point (dest k)) := by
  have certificate : trial 3 (include_str "SixData/cone03.txt") = true := by native_decide
  exact solve_spec certificate hx imp

theorem upgrade4 {x b : X} (hx : Box rows x) (imp : ip b (point (seed 4)) < ip b x) :
    ∃ k, ip b (point (seed 4)) < ip b (point (dest k)) := by
  have certificate : trial 4 (include_str "SixData/cone04.txt") = true := by native_decide
  exact solve_spec certificate hx imp

theorem upgrade6 {x b : X} (hx : Box rows x) (imp : ip b (point (seed 6)) < ip b x) :
    ∃ k, ip b (point (seed 6)) < ip b (point (dest k)) := by
  have certificate : trial 6 (include_str "SixData/cone06.txt") = true := by native_decide
  exact solve_spec certificate hx imp

theorem upgrade8 {x b : X} (hx : Box rows x) (imp : ip b (point (seed 8)) < ip b x) :
    ∃ k, ip b (point (seed 8)) < ip b (point (dest k)) := by
  have certificate : trial 8 (include_str "SixData/cone08.txt") = true := by native_decide
  exact solve_spec certificate hx imp

theorem upgrade9 {x b : X} (hx : Box rows x) (imp : ip b (point (seed 9)) < ip b x) :
    ∃ k, ip b (point (seed 9)) < ip b (point (dest k)) := by
  have certificate : trial 9 (include_str "SixData/cone09.txt") = true := by native_decide
  exact solve_spec certificate hx imp

theorem upgrade10 {x b : X} (hx : Box rows x) (imp : ip b (point (seed 10)) < ip b x) :
    ∃ k, ip b (point (seed 10)) < ip b (point (dest k)) := by
  have certificate : trial 10 (include_str "SixData/cone10.txt") = true := by native_decide
  exact solve_spec certificate hx imp

theorem upgrade11 {x b : X} (hx : Box rows x) (imp : ip b (point (seed 11)) < ip b x) :
    ∃ k, ip b (point (seed 11)) < ip b (point (dest k)) := by
  have certificate : trial 11 (include_str "SixData/cone11.txt") = true := by native_decide
  exact solve_spec certificate hx imp

theorem upgrade12 {x b : X} (hx : Box rows x) (imp : ip b (point (seed 12)) < ip b x) :
    ∃ k, ip b (point (seed 12)) < ip b (point (dest k)) := by
  have certificate : trial 12 (include_str "SixData/cone12.txt") = true := by native_decide
  exact solve_spec certificate hx imp

theorem upgrade13 {x b : X} (hx : Box rows x) (imp : ip b (point (seed 13)) < ip b x) :
    ∃ k, ip b (point (seed 13)) < ip b (point (dest k)) := by
  have certificate : trial 13 (include_str "SixData/cone13.txt") = true := by native_decide
  exact solve_spec certificate hx imp

theorem upgrade14 {x b : X} (hx : Box rows x) (imp : ip b (point (seed 14)) < ip b x) :
    ∃ k, ip b (point (seed 14)) < ip b (point (dest k)) := by
  have certificate : trial 14 (include_str "SixData/cone14.txt") = true := by native_decide
  exact solve_spec certificate hx imp

theorem upgrade15 {x b : X} (hx : Box rows x) (imp : ip b (point (seed 15)) < ip b x) :
    ∃ k, ip b (point (seed 15)) < ip b (point (dest k)) := by
  have certificate : trial 15 (include_str "SixData/cone15.txt") = true := by native_decide
  exact solve_spec certificate hx imp

theorem upgrade16 {x b : X} (hx : Box rows x) (imp : ip b (point (seed 16)) < ip b x) :
    ∃ k, ip b (point (seed 16)) < ip b (point (dest k)) := by
  have certificate : trial 16 (include_str "SixData/cone16.txt") = true := by native_decide
  exact solve_spec certificate hx imp

theorem upgrade17 {x b : X} (hx : Box rows x) (imp : ip b (point (seed 17)) < ip b x) :
    ∃ k, ip b (point (seed 17)) < ip b (point (dest k)) := by
  have certificate : trial 17 (include_str "SixData/cone17.txt") = true := by native_decide
  exact solve_spec certificate hx imp

theorem upgrade18 {x b : X} (hx : Box rows x) (imp : ip b (point (seed 18)) < ip b x) :
    ∃ k, ip b (point (seed 18)) < ip b (point (dest k)) := by
  have certificate : trial 18 (include_str "SixData/cone18.txt") = true := by native_decide
  exact solve_spec certificate hx imp

theorem upgrade19 {x b : X} (hx : Box rows x) (imp : ip b (point (seed 19)) < ip b x) :
    ∃ k, ip b (point (seed 19)) < ip b (point (dest k)) := by
  have certificate : trial 19 (include_str "SixData/cone19.txt") = true := by native_decide
  exact solve_spec certificate hx imp

theorem upgrade20 {x b : X} (hx : Box rows x) (imp : ip b (point (seed 20)) < ip b x) :
    ∃ k, ip b (point (seed 20)) < ip b (point (dest k)) := by
  have certificate : trial 20 (include_str "SixData/cone20.txt") = true := by native_decide
  exact solve_spec certificate hx imp

theorem upgrade21 {x b : X} (hx : Box rows x) (imp : ip b (point (seed 21)) < ip b x) :
    ∃ k, ip b (point (seed 21)) < ip b (point (dest k)) := by
  have certificate : trial 21 (include_str "SixData/cone21.txt") = true := by native_decide
  exact solve_spec certificate hx imp

theorem upgrade22 {x b : X} (hx : Box rows x) (imp : ip b (point (seed 22)) < ip b x) :
    ∃ k, ip b (point (seed 22)) < ip b (point (dest k)) := by
  have certificate : trial 22 (include_str "SixData/cone22.txt") = true := by native_decide
  exact solve_spec certificate hx imp

theorem upgrade23 {x b : X} (hx : Box rows x) (imp : ip b (point (seed 23)) < ip b x) :
    ∃ k, ip b (point (seed 23)) < ip b (point (dest k)) := by
  have certificate : trial 23 (include_str "SixData/cone23.txt") = true := by native_decide
  exact solve_spec certificate hx imp

theorem upgrade24 {x b : X} (hx : Box rows x) (imp : ip b (point (seed 24)) < ip b x) :
    ∃ k, ip b (point (seed 24)) < ip b (point (dest k)) := by
  have certificate : trial 24 (include_str "SixData/cone24.txt") = true := by native_decide
  exact solve_spec certificate hx imp

theorem upgrade25 {x b : X} (hx : Box rows x) (imp : ip b (point (seed 25)) < ip b x) :
    ∃ k, ip b (point (seed 25)) < ip b (point (dest k)) := by
  have certificate : trial 25 (include_str "SixData/cone25.txt") = true := by native_decide
  exact solve_spec certificate hx imp

end OpenRecursion.Math.Six
