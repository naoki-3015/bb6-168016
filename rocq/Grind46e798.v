Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 733). *)
Lemma NUM78X3975 : 238836993 = 2 * 30339020 + 178158953.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
