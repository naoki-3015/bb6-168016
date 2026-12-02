Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 280). *)
Lemma NUM76X594 : 119744994 = 119744996 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
