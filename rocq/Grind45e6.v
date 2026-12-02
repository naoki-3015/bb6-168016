Require Import Arith Lia.

(* NUM77X factored numeral identities (chunk 14). *)
Lemma NUM77X30 : 3919400028608 = S 3919400028607.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
