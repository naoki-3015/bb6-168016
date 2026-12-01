Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 471). *)
Lemma NUM75X1180 : 68924000 = S 68923999.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
