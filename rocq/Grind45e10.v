Require Import Arith Lia.

(* NUM77X factored numeral identities (chunk 18). *)
Lemma NUM77X6 : 325047868714 = 325047868716 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
