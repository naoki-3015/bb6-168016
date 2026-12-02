Require Import Arith Lia.

(* NUM77X factored numeral identities (chunk 11). *)
Lemma NUM77X38 : 3919400028609 = S 3919400028608.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
