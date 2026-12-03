Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 565). *)
Lemma NUM78X267 : 677535726 = 2 * 59688366 + 558158994.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
