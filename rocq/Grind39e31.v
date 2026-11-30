Require Import Arith Lia.

(* NUM71X factored numeral identities (chunk 37). *)
Lemma NUM71X163 : 690615534 = 2 * 345307766 + 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
