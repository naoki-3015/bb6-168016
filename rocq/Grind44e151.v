Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 234). *)
Lemma NUM76X1121 : 173231475 = 173231477 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
