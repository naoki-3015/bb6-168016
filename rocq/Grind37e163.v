Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 79). *)
Lemma NUM69X761 : 325197961 = 325197963 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
