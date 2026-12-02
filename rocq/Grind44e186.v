Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 266). *)
Lemma NUM76X486 : 127774828 = 127774830 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
