Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 309). *)
Lemma NUM76X316 : 84803870 = 84803871 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
