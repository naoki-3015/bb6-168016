Require Import Arith Lia.

(* NUM77X factored numeral identities (chunk 12). *)
Lemma NUM77X26 : 3919400028608 = 3919400028609 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
