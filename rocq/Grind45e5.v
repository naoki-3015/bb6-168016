Require Import Arith Lia.

(* NUM77X factored numeral identities (chunk 13). *)
Lemma NUM77X28 : 3919400028608 = 2 * 1959700014302 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
