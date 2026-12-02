Require Import Arith Lia.

(* NUM77X factored numeral identities (chunk 37). *)
Lemma NUM77X9 : 7334756707 = 2 * 3667378352 + 3.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
