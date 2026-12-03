Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 791). *)
Lemma NUM78X2663 : 172563566 = 172563567 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
