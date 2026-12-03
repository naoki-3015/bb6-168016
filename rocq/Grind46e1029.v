Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 941). *)
Lemma NUM78X1726 : 79397487 = S 79397486.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
