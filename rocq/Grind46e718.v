Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 661). *)
Lemma NUM78X518 : 319405510 = 2 * 159702752 + 6.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
