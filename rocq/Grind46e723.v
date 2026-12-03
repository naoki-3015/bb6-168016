Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 666). *)
Lemma NUM78X3143 : 295430933 = 295430932 + 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
