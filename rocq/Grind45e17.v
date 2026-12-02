Require Import Arith Lia.

(* NUM77X factored numeral identities (chunk 24). *)
Lemma NUM77X23 : 215795944656 = S 215795944655.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
