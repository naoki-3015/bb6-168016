Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 141). *)
Lemma NUM69X413 : 74020235 = 74020237 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
