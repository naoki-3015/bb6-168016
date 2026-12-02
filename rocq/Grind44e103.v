Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 191). *)
Lemma NUM76X855 : 329246527 = 329246529 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
