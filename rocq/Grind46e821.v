Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 754). *)
Lemma NUM78X1401 : 216110648 = 2 * 108055321 + 6.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
