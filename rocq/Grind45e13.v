Require Import Arith Lia.

(* NUM77X factored numeral identities (chunk 20). *)
Lemma NUM77X8 : 325047868712 = 2 * 54625962027 + 215795944658.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
