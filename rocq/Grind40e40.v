Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 134). *)
Lemma NUM72X549 : 553105751 = 553105753 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
