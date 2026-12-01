Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 277). *)
Lemma NUM75X56 : 297937660 = 297937661 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
