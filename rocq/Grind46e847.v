Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 778). *)
Lemma NUM78X2018 : 186910812 = 186910814 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
