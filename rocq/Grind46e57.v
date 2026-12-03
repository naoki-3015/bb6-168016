Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 1049). *)
Lemma NUM78X4497 : 51762730 = S 51762729.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
