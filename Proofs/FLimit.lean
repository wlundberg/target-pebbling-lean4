import FReal
import FResults

namespace FP

theorem limit_ratio (r : Bool) :
    (24 : ℝ) / 23 ≤ Filter.liminf (fun n =>
      (targetNumber (demand n r) : ℝ) / pebblingNumber n r 2) Filter.atTop :=
  real_liminf (fun n => pebblingNumber n r 2) (fun n => targetNumber (demand n r))
    (fun n => positive n r) (fun n => twice n r) (ratio r)

end FP
