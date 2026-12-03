Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 665). *)
Lemma NUM78X517 : 319405506 = 2 * 159702752 + 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
