Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 469). *)
Lemma NUM75X1176 : 68924000 = 68924001 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
