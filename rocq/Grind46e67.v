Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 1058). *)
Lemma NUM78X3691 : 48945610 = S 48945609.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
