Require Import Arith Lia.

(* NUM77X factored numeral identities (chunk 17). *)
Lemma NUM77X1 : 1959700014302 = S 1959700014301.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
