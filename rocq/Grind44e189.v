Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 269). *)
Lemma NUM76X493 : 127774824 = 2 * 517010 + 126740804.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
