Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 1063). *)
Lemma NUM78X2930 : 48129655 = S 48129654.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
