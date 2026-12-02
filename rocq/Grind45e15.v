Require Import Arith Lia.

(* NUM77X factored numeral identities (chunk 22). *)
Lemma NUM77X14 : 215795944656 = 215795944658 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
