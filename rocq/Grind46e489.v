Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 455). *)
Lemma NUM78X1786 : 1158387560 = 1158387562 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
