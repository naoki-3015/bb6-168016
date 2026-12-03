Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 723). *)
Lemma NUM78X1974 : 246371162 = 246371164 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
