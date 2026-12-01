Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 497). *)
Lemma NUM75X1992 : 55194102 = 2 * 27597049 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
