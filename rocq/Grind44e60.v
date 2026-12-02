Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 152). *)
Lemma NUM76X31 : 815098300 = 815098302 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
