Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 583). *)
Lemma NUM78X3801 : 563772796 = 2 * 281886396 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
