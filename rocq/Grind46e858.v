Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 788). *)
Lemma NUM78X4084 : 178158949 = 178158951 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
