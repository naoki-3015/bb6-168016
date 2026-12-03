Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 518). *)
Lemma NUM78X71 : 762235558 = S 762235557.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
