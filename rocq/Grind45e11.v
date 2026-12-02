Require Import Arith Lia.

(* NUM77X factored numeral identities (chunk 19). *)
Lemma NUM77X7 : 325047868712 = 325047868714 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
