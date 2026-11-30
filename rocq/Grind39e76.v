Require Import Arith Lia.

(* NUM71X factored numeral identities (chunk 78). *)
Lemma NUM71X15 : 42618607 = 42618609 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
