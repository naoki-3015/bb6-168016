Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 683). *)
Lemma NUM78X3802 : 286139069 = S 286139068.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
