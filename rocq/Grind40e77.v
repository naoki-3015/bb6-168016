Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 168). *)
Lemma NUM72X722 : 242752931 = 242752933 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
