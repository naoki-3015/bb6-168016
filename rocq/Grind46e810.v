Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 744). *)
Lemma NUM78X3136 : 227087650 = S 227087649.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
