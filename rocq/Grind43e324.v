Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 390). *)
Lemma NUM75X171 : 126150656 = 126150658 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
