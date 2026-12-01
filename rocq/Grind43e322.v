Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 389). *)
Lemma NUM75X170 : 126150658 = 126150660 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
