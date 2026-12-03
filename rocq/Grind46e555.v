Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 514). *)
Lemma NUM78X1956 : 777332042 = S 777332041.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
