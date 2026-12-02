Require Import Arith Lia.

(* NUM77X factored numeral identities (chunk 1). *)
Lemma NUM77X2 : 11684714049074 = 11684714049076 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
