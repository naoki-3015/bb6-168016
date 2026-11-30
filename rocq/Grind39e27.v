Require Import Arith Lia.

(* NUM71X factored numeral identities (chunk 33). *)
Lemma NUM71X164 : 690615538 = 2 * 345307766 + 6.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
