Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 105). *)
Lemma NUM69X768 : 130744076 = 130744078 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
