Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 80). *)
Lemma NUM69X762 : 325197959 = 325197961 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
