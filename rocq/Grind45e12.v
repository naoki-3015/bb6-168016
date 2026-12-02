Require Import Arith Lia.

(* NUM77X factored numeral identities (chunk 2). *)
Lemma NUM77X3 : 11684714049072 = 11684714049074 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
