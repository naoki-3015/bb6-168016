Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 1092). *)
Lemma NUM78X3366 : 40814554 = S 40814553.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
